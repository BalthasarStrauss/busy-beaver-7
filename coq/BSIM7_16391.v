(* BSIM7_16391.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16391) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21620223767144 ops=21609601 p=10 *)
Lemma bsim_16391_00 : halts (TM_from_str "1RB0RE_0RC1RE_1LD1RA_0RB---_1RF0LF_1LG0RD_0LG1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21609617). vm_cast_no_check (eq_refl (Some true)). Qed.
