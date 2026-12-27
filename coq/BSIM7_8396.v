(* BSIM7_8396.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8396) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120175456990965 ops=39450457 p=10 *)
Lemma bsim_8396_00 : halts (TM_from_str "1RB0LF_1LC1RE_0LD0LC_1RE1RB_0RF---_1LF1RG_0RA1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39450473). vm_cast_no_check (eq_refl (Some true)). Qed.
