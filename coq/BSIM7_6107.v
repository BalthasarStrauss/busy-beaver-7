(* BSIM7_6107.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6107) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42668936258 ops=23029703 p=12 *)
Lemma bsim_6107_00 : halts (TM_from_str "1RB1RD_1LC0RA_0LA1LD_1RE1LD_---1RF_0RC0LG_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23029719). vm_cast_no_check (eq_refl (Some true)). Qed.
