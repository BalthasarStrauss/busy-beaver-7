(* BSIM7_10912.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10912) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86673170550046 ops=45988542 p=12 *)
Lemma bsim_10912_00 : halts (TM_from_str "1RB1RD_1RC0LD_1LA0RA_---0RE_1RF0LG_1LG1RB_1LE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45988558). vm_cast_no_check (eq_refl (Some true)). Qed.
