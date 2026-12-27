(* BSIM7_3222.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3222) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51210807180773 ops=25957743 p=12 *)
Lemma bsim_3222_00 : halts (TM_from_str "1RB0LD_1RC1RF_1LA0LB_0LC1LE_1LD0LG_0RA0RE_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25957759). vm_cast_no_check (eq_refl (Some true)). Qed.
