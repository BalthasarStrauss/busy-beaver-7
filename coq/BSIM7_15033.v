(* BSIM7_15033.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15033) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42691249951 ops=21822137 p=12 *)
Lemma bsim_15033_00 : halts (TM_from_str "1RB1LC_1LA1RB_1LA0LD_0LE1LE_1RG1RF_1RE1LD_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21822153). vm_cast_no_check (eq_refl (Some true)). Qed.
