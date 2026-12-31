(* BSIM7_18689.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18689) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23853764608066 ops=24239033 p=12 *)
Lemma bsim_18689_00 : halts (TM_from_str "1RB1LC_0LA0RD_1LA0LF_0RE1RD_0RB1RE_1LG1LE_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24239049). vm_cast_no_check (eq_refl (Some true)). Qed.
