(* BSIM7_10809.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10809) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128512318103026 ops=45381147 p=12 *)
Lemma bsim_10809_00 : halts (TM_from_str "1RB0RD_1LC0RE_1LD0LC_1RA0LC_1RF---_0RD0RG_0RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45381163). vm_cast_no_check (eq_refl (Some true)). Qed.
