(* BSIM7_5685.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5685) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106324809677 ops=35946549 p=12 *)
Lemma bsim_5685_00 : halts (TM_from_str "1RB0LD_0RC0RF_1LD0RA_1LE1LF_0LA1LC_1LE1RG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35946565). vm_cast_no_check (eq_refl (Some true)). Qed.
