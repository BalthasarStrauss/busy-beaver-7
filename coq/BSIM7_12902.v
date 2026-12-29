(* BSIM7_12902.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12902) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128669941101891 ops=37822741 p=12 *)
Lemma bsim_12902_00 : halts (TM_from_str "1RB0RD_1LC0LF_1LE0RA_1LC0RF_1RF0LD_0RG1RA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37822757). vm_cast_no_check (eq_refl (Some true)). Qed.
