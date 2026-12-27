(* BSIM7_9337.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9337) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40582214046 ops=41874806 p=12 *)
Lemma bsim_9337_00 : halts (TM_from_str "1RB1LC_0LC1RF_1LE0RD_1LE1RD_1LA0LG_---1RB_1RC1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41874822). vm_cast_no_check (eq_refl (Some true)). Qed.
