(* BSIM7_6168.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6168) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102696565534 ops=32179180 p=8 *)
Lemma bsim_6168_00 : halts (TM_from_str "1RB0RA_1LC0LF_1LD0LC_1LE0LA_1LF1RE_1LG1RD_1RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32179196). vm_cast_no_check (eq_refl (Some true)). Qed.
