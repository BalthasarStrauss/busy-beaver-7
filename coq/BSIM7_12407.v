(* BSIM7_12407.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12407) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124058471319135 ops=40147977 p=8 *)
Lemma bsim_12407_00 : halts (TM_from_str "1RB0LC_0RC0LD_1LD1LE_1LA0RA_1RF1LG_---1RB_0RF1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40147993). vm_cast_no_check (eq_refl (Some true)). Qed.
