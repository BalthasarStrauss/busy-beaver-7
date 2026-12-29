(* BSIM7_14781.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14781) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23208876819048 ops=23521155 p=12 *)
Lemma bsim_14781_00 : halts (TM_from_str "1RB0RE_0RC1RA_1RD1RG_1LE0LD_1RF0LD_1RA0RF_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23521171). vm_cast_no_check (eq_refl (Some true)). Qed.
