(* BSIM7_256.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 256) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=221434225166961 ops=81555079 p=12 *)
Lemma bsim_256_00 : halts (TM_from_str "1RB0LC_0LC1RE_---1LD_1RB1LF_1RB0RF_1RG0LA_1LF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 81555095). vm_cast_no_check (eq_refl (Some true)). Qed.
