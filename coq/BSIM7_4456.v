(* BSIM7_4456.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4456) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80068485021984 ops=27900440 p=8 *)
Lemma bsim_4456_00 : halts (TM_from_str "1RB0LE_1LC1RF_1LE0LD_0LB---_0RB1LG_1LE0RG_0LE0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27900456). vm_cast_no_check (eq_refl (Some true)). Qed.
