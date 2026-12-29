(* BSIM7_12207.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12207) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11506671697584 ops=38038766 p=10 *)
Lemma bsim_12207_00 : halts (TM_from_str "1RB1RF_0RC---_1RD0RA_1LE0LD_0LA1LD_1RG1LG_0RA1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 38038782). vm_cast_no_check (eq_refl (Some true)). Qed.
