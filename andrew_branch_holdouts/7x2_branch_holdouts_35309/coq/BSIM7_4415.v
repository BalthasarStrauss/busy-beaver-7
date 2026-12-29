(* BSIM7_4415.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4415) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108724266005565 ops=51975275 p=12 *)
Lemma bsim_4415_00 : halts (TM_from_str "1RB0LB_1LC0RF_---1RD_1LA1LE_0LE0LD_1RA0RG_1LA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51975291). vm_cast_no_check (eq_refl (Some true)). Qed.
