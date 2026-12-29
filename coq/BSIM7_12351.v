(* BSIM7_12351.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12351) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17646620588501 ops=32489539 p=12 *)
Lemma bsim_12351_00 : halts (TM_from_str "1RB1LC_0RC0RF_1RD0LD_1LC0LE_0LG1RF_0RA0LB_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32489555). vm_cast_no_check (eq_refl (Some true)). Qed.
