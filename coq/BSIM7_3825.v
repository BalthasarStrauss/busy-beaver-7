(* BSIM7_3825.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3825) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38541978595797 ops=25942519 p=10 *)
Lemma bsim_3825_00 : halts (TM_from_str "1RB0RA_1LC1LG_1RD1LB_0RF0RE_---0RC_1LA1RF_1LB0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25942535). vm_cast_no_check (eq_refl (Some true)). Qed.
