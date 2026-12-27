(* BSIM7_10852.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10852) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105182290813304 ops=45622169 p=12 *)
Lemma bsim_10852_00 : halts (TM_from_str "1RB1LG_1RC0LD_0LB1RF_1LE1RE_1LB0LA_0RC0RF_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45622185). vm_cast_no_check (eq_refl (Some true)). Qed.
