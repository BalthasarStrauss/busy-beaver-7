(* BSIM7_3506.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3506) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11096329570667 ops=25474880 p=12 *)
Lemma bsim_3506_00 : halts (TM_from_str "1RB1LG_1LC0RE_1LD0LC_1LA1LB_---1RF_1RD0RF_1LG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25474896). vm_cast_no_check (eq_refl (Some true)). Qed.
