(* BSIM7_3017.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3017) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37765322896177 ops=32362603 p=12 *)
Lemma bsim_3017_00 : halts (TM_from_str "1RB0RF_0RC0LA_1RD1LE_1LE1LG_1RA0LD_0RG---_0LE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32362619). vm_cast_no_check (eq_refl (Some true)). Qed.
