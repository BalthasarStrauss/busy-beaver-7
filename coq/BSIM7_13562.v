(* BSIM7_13562.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13562) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35924210522 ops=20310183 p=12 *)
Lemma bsim_13562_00 : halts (TM_from_str "1RB1LB_0LC1RF_---0LD_1LE1RF_1LA1RG_0RD0RE_1LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20310199). vm_cast_no_check (eq_refl (Some true)). Qed.
