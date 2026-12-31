(* BSIM7_17668.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17668) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4745604461269 ops=24852102 p=12 *)
Lemma bsim_17668_00 : halts (TM_from_str "1RB---_1RC0RB_1LD0LF_0LE0LD_0RF1LD_1LA1RG_0RF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24852118). vm_cast_no_check (eq_refl (Some true)). Qed.
