(* BSIM7_17734.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17734) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42558507114178 ops=23477451 p=12 *)
Lemma bsim_17734_00 : halts (TM_from_str "1RB1LF_1RC1RD_1LD0LA_1LE0RD_1LA1LG_0LE1LF_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23477467). vm_cast_no_check (eq_refl (Some true)). Qed.
