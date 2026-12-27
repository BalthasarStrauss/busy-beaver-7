(* BSIM7_7676.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7676) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39418337290960 ops=27681175 p=12 *)
Lemma bsim_7676_00 : halts (TM_from_str "1RB1LD_1RC0RB_0LA0LG_1LG1LE_0LF---_1LA1LC_0RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27681191). vm_cast_no_check (eq_refl (Some true)). Qed.
