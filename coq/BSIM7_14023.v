(* BSIM7_14023.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14023) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1584161434339 ops=23503063 p=4 *)
Lemma bsim_14023_00 : halts (TM_from_str "1RB1LF_0RC0RE_1RD0RF_1LE1RD_0RA0LD_1RG1RE_---0RA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23503079). vm_cast_no_check (eq_refl (Some true)). Qed.
