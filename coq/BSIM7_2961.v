(* BSIM7_2961.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2961) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7118261282318 ops=24852102 p=12 *)
Lemma bsim_2961_00 : halts (TM_from_str "1RB0RE_1RC0RB_1LD0LF_1LA0LD_---0LC_1LA1RG_0RF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24852118). vm_cast_no_check (eq_refl (Some true)). Qed.
