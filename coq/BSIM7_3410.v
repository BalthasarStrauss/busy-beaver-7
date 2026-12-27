(* BSIM7_3410.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3410) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118747079641074 ops=39005996 p=10 *)
Lemma bsim_3410_00 : halts (TM_from_str "1RB0LG_1LC0RD_0LE0LD_0RB1LA_1LF---_1RG1LG_0LA0RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39006012). vm_cast_no_check (eq_refl (Some true)). Qed.
