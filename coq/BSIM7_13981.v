(* BSIM7_13981.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13981) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48783377866 ops=23227616 p=12 *)
Lemma bsim_13981_00 : halts (TM_from_str "1RB0LD_1LC0RF_1LA1RD_0RB1LE_---1RF_1RD1LG_0LF1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227632). vm_cast_no_check (eq_refl (Some true)). Qed.
