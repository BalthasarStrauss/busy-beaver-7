(* BSIM7_9839.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9839) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179123310475 ops=43093092 p=6 *)
Lemma bsim_9839_00 : halts (TM_from_str "1RB---_1RC0LD_1LB0LG_0RF0LE_1RF1LD_1LB1RG_0RE1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 43093108). vm_cast_no_check (eq_refl (Some true)). Qed.
