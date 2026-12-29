(* BSIM7_11573.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11573) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672569516769 ops=31518093 p=7 *)
Lemma bsim_11573_00 : halts (TM_from_str "1RB0LD_1RC1RE_1LA---_0LE1LC_0RG1LF_1LA0RF_0LC0LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31518109). vm_cast_no_check (eq_refl (Some true)). Qed.
