(* BSIM7_10925.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10925) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=189489390985101 ops=46096979 p=12 *)
Lemma bsim_10925_00 : halts (TM_from_str "1RB0LF_0RC0RF_1LD0RA_1LE0LD_0RA1LD_1RG0RF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46096995). vm_cast_no_check (eq_refl (Some true)). Qed.
