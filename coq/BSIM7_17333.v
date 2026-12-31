(* BSIM7_17333.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17333) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19012999171748 ops=22022949 p=12 *)
Lemma bsim_17333_00 : halts (TM_from_str "1RB0LD_0RC1RE_0LD0RF_1LA1LD_1RB0RA_0RC1RG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22022965). vm_cast_no_check (eq_refl (Some true)). Qed.
