(* BSIM7_10856.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10856) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79809462775 ops=45625502 p=12 *)
Lemma bsim_10856_00 : halts (TM_from_str "1RB0LE_1LC1RA_1RD1LC_---1LB_1RF1LA_1RG1RD_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45625518). vm_cast_no_check (eq_refl (Some true)). Qed.
