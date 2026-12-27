(* BSIM7_3652.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3652) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16689352338011 ops=20927430 p=12 *)
Lemma bsim_3652_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LA1RG_0LA0RE_1LF---_0LA0RG_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20927446). vm_cast_no_check (eq_refl (Some true)). Qed.
