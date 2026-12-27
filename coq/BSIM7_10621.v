(* BSIM7_10621.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10621) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=177573934990362 ops=30688167 p=12 *)
Lemma bsim_10621_00 : halts (TM_from_str "1RB0LD_1RC0RB_1LA1LC_1LF0LE_1LC---_1LG1RF_1LA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30688183). vm_cast_no_check (eq_refl (Some true)). Qed.
