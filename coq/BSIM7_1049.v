(* BSIM7_1049.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1049) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=444059491703 ops=86407226 p=12 *)
Lemma bsim_1049_00 : halts (TM_from_str "1RB1LA_1LA0RC_0RF0RD_1LE1LD_0LA1RG_---1LG_0RG1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86407242). vm_cast_no_check (eq_refl (Some true)). Qed.
