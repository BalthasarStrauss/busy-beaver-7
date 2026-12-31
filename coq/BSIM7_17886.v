(* BSIM7_17886.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17886) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39330377961889 ops=25090043 p=12 *)
Lemma bsim_17886_00 : halts (TM_from_str "1RB1RG_0RC0LC_1LD1RA_1LE0LD_1RC0RF_0RB1LF_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25090059). vm_cast_no_check (eq_refl (Some true)). Qed.
