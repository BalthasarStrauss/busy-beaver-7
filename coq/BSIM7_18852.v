(* BSIM7_18852.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18852) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17592408602917 ops=25164820 p=12 *)
Lemma bsim_18852_00 : halts (TM_from_str "1RB1RF_0RC---_1RD0LC_1LE0RA_0LE1LC_1RG1LF_0RE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25164836). vm_cast_no_check (eq_refl (Some true)). Qed.
