(* BSIM7_10506.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10506) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=198602076717741 ops=44761979 p=12 *)
Lemma bsim_10506_00 : halts (TM_from_str "1RB1RF_1LC---_1RC0LD_1LE0LG_1RA1RF_0RE0RF_0LC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44761995). vm_cast_no_check (eq_refl (Some true)). Qed.
