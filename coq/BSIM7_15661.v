(* BSIM7_15661.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15661) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301652667408 ops=27083432 p=12 *)
Lemma bsim_15661_00 : halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA0RD_0LG---_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27083448). vm_cast_no_check (eq_refl (Some true)). Qed.
