(* BSIM7_1912.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1912) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3990822497187 ops=7679184 p=12 *)
Lemma bsim_1912_00 : halts (TM_from_str "1RB---_1RC0RA_1LD1RB_1RE0LD_0LF0RF_1RG1LD_1LD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7679200). vm_cast_no_check (eq_refl (Some true)). Qed.
