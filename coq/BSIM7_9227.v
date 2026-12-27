(* BSIM7_9227.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9227) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=126265631592 ops=41510015 p=12 *)
Lemma bsim_9227_00 : halts (TM_from_str "1RB1LC_1LA1RG_0LD1LA_1RE1LG_0RF0LD_---1RE_1RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41510031). vm_cast_no_check (eq_refl (Some true)). Qed.
