(* BSIM7_145.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 145) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17397627103 ops=264738957 p=12 *)
Lemma bsim_145_00 : halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_0LE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 264738973). vm_cast_no_check (eq_refl (Some true)). Qed.
