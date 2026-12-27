(* BSIM7_6921.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6921) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61528678119452 ops=38239137 p=12 *)
Lemma bsim_6921_00 : halts (TM_from_str "1RB1RF_1LC0RA_1LA0LD_0LE0LD_1LC1LB_1RG1RD_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38239153). vm_cast_no_check (eq_refl (Some true)). Qed.
