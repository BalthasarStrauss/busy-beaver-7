(* BSIM7_1837.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1837) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=314724129134801 ops=26801808 p=12 *)
Lemma bsim_1837_00 : halts (TM_from_str "1RB1RE_1LC1RG_1RD1LC_1RA1LA_1RF0LE_0RC---_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26801824). vm_cast_no_check (eq_refl (Some true)). Qed.
