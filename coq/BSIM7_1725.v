(* BSIM7_1725.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1725) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72328381501014 ops=25530042 p=12 *)
Lemma bsim_1725_00 : halts (TM_from_str "1RB1RE_1RC1RF_0RD1LG_0LE0RC_1LF---_1RA0LF_1RG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25530058). vm_cast_no_check (eq_refl (Some true)). Qed.
