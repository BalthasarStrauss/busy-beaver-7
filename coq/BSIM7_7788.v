(* BSIM7_7788.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7788) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=150684113511 ops=30550986 p=12 *)
Lemma bsim_7788_00 : halts (TM_from_str "1RB1LC_0LA1RE_0LD1LC_1RA1LE_1LF0RC_1RG0RE_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30551002). vm_cast_no_check (eq_refl (Some true)). Qed.
