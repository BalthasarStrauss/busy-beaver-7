(* BSIM7_6502.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6502) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82266649230 ops=22512885 p=12 *)
Lemma bsim_6502_00 : halts (TM_from_str "1RB1RA_1RC1RD_0RD1RG_1LE0LE_0LA1LF_1LB0LB_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22512901). vm_cast_no_check (eq_refl (Some true)). Qed.
