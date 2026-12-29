(* BSIM7_1535.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1535) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=399598883795 ops=2827000 p=12 *)
Lemma bsim_1535_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_1LG0LE_0LF---_1RA0LD_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2827016). vm_cast_no_check (eq_refl (Some true)). Qed.
