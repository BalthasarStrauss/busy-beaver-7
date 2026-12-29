(* BSIM7_12600.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12600) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55852093772 ops=41026682 p=12 *)
Lemma bsim_12600_00 : halts (TM_from_str "1RB1RD_0RC1RF_0LD0RE_1LE0RG_---0LF_1RA1LF_0LA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41026698). vm_cast_no_check (eq_refl (Some true)). Qed.
