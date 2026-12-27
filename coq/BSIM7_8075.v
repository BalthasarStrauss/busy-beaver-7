(* BSIM7_8075.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8075) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116910972649 ops=31791696 p=8 *)
Lemma bsim_8075_00 : halts (TM_from_str "1RB1LC_1LA0RD_1LD0LG_1LE0RB_0LF0RE_1RA1LA_0LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31791712). vm_cast_no_check (eq_refl (Some true)). Qed.
