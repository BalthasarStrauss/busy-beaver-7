(* BSIM7_4261.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4261) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=194073229541 ops=34464025 p=12 *)
Lemma bsim_4261_00 : halts (TM_from_str "1RB0LF_1LC0RD_0LG1LD_0LE1LE_1RA1LC_0RE1RF_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34464041). vm_cast_no_check (eq_refl (Some true)). Qed.
