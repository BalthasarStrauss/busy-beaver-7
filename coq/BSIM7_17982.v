(* BSIM7_17982.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17982) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63331091720926 ops=21670029 p=12 *)
Lemma bsim_17982_00 : halts (TM_from_str "1RB0LF_0RC1RD_1RD0LE_1LC1RG_1RF0LE_0LA1LC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21670045). vm_cast_no_check (eq_refl (Some true)). Qed.
