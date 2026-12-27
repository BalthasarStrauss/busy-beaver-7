(* BSIM7_10445.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10445) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54336340996696 ops=44554542 p=12 *)
Lemma bsim_10445_00 : halts (TM_from_str "1RB1LF_0RC---_1RD0RF_1LE0RE_0LA0LD_0RE1RG_0RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44554558). vm_cast_no_check (eq_refl (Some true)). Qed.
