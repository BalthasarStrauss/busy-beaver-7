(* BSIM7_1417.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1417) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65676974995 ops=21981953 p=8 *)
Lemma bsim_1417_00 : halts (TM_from_str "1RB1LF_0LC0RF_---1LD_1RE1LA_1RF0RD_0LG1LB_0RA1LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21981969). vm_cast_no_check (eq_refl (Some true)). Qed.
