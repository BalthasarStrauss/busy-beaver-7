(* BSIM7_10932.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10932) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106928841453 ops=46138059 p=10 *)
Lemma bsim_10932_00 : halts (TM_from_str "1RB0RE_1LC0RA_0RE1LD_0LC0RF_1LA1RD_1RG0LD_---1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 46138075). vm_cast_no_check (eq_refl (Some true)). Qed.
