(* BSIM7_17013.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17013) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1584161307785 ops=23503063 p=4 *)
Lemma bsim_17013_00 : halts (TM_from_str "1RB1LF_0RC0RE_1RD0RF_1LE1RD_0RA0LD_1RG1RF_---0RA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23503079). vm_cast_no_check (eq_refl (Some true)). Qed.
