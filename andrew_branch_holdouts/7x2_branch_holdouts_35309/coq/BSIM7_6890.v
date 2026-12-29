(* BSIM7_6890.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6890) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118912535170 ops=228239514 p=4 *)
Lemma bsim_6890_00 : halts (TM_from_str "1RB0RF_0LC---_1LE0RD_1LB0LC_0LF0LD_1RG1LE_0RA0RG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 228239530). vm_cast_no_check (eq_refl (Some true)). Qed.
