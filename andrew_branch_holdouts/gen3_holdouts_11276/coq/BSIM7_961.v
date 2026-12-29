(* BSIM7_961.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 961) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59734367780 ops=54137360 p=12 *)
Lemma bsim_961_00 : halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54137376). vm_cast_no_check (eq_refl (Some true)). Qed.
