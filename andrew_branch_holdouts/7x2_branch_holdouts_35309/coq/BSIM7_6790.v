(* BSIM7_6790.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6790) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1447169673182 ops=206789821 p=4 *)
Lemma bsim_6790_00 : halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1LA_1LF1LC_0LB0RA_1RF---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 206789837). vm_cast_no_check (eq_refl (Some true)). Qed.
