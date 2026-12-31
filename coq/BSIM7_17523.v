(* BSIM7_17523.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17523) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53026949113 ops=24738373 p=12 *)
Lemma bsim_17523_00 : halts (TM_from_str "1RB1LA_0RC0RF_1LD0LA_1LE0LG_0LA1LC_1RD0RC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24738389). vm_cast_no_check (eq_refl (Some true)). Qed.
